<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import Child_4 from './Child_4.svelte';
	import Last_4 from './Last_4.svelte';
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
<p>{s0}</p><Child_4 s0={s0} s1={s1} /><q>{s1}</q><Last_4 v0={s0} />
