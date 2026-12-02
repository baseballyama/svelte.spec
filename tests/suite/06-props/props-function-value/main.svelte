<script>
	import Wrapper from './Wrapper.svelte';
	import Wrapper2 from './Wrapper2.svelte';

	let count = $state(0);

	let getter = $derived.by(() => {
		const copy = count;
		return () => copy;
	});
</script>

<button onclick={() => count++}>inc</button>
<Wrapper {getter} />
<Wrapper2 {getter} />
<Wrapper />
<Wrapper2 />
