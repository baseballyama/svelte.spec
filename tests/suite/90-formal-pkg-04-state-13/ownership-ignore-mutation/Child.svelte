<script>
	let { object } = $props();
	const key = 'count';
	export const refs = () => ({ object, key });
	export const ops = {
	0: () => {
		// svelte-ignore ownership_invalid_mutation
		object.count += 1;
	},
	1: () => {
		// svelte-ignore ownership_invalid_mutation and the reason
		object.inner.n += 1;
	},
	2: () => {
		// svelte-ignore state_referenced_locally, ownership_invalid_mutation
		console.log((object.count = 4));
	},
	3: () => {
		// svelte-ignore ownership_invalid_binding
		object.count += 1;
	},
	4: () => {
		// svelte-ignore state_referenced_locally ownership_invalid_mutation
		object.count += 1;
	},
	5: () => {
		// see svelte-ignore ownership_invalid_mutation
		object.count += 1;
	},
	6: () => {
		// svelte-ignore ownership_invalid_mutation
		object.count++;
	},
	7: () => {
		console.log(/* svelte-ignore ownership_invalid_mutation */ object.count++);
	},
	8: () => {
		console.log(/* svelte-ignore ownership_invalid_mutation */ (object.count = 8));
	},
	9: () => {
		console.log(/* svelte-ignore ownership_invalid_binding */ object.count++);
	},
	10: () => {
		console.log(/* svelte-ignore ownership_invalid_mutation */ [object.count++, --object.count], object.count++);
	},
	11: () => {
		(/* svelte-ignore ownership_invalid_mutation */ object).count = 9;
	}
	};
</script>
