<svelte:options runes={true} />
<script>
	import Child_0 from './Child_0.svelte';
	import Last_0 from './Last_0.svelte';
	let { given } = $props();
	let s0 = $state(1);
	let s1 = $state(5);
	given((writes) => {
		for (const [i, value] of writes) {
			if (i === 0) s0 = value;
			if (i === 1) s1 = value;
		}
	});
</script>
<p>{s0}</p><Child_0 s0={s0} s1={s1} /><q>{s1}</q><Last_0 v0={s0} />
