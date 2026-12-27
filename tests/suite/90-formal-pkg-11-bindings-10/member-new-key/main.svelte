<script>
	import Child from './Child.svelte';

	const o = $state({ a: true });
	const q = $state({ a: 1 });
	let key = $state('b');
	export const used = { objects: [o, q], key: (k) => (key = k), child: {} };

	for (const x of [o, q]) $effect(() => console.log(String(x.b)));
</script>

<input type="checkbox" bind:indeterminate={o[key]} />
<Child bind:x={q[key]} child={used.child} />
