<script>
	import A from './A.svelte';
	import B from './B.svelte';

	let flag = $state(true);
	const Current = $derived(flag ? A : B);
</script>

<button onclick={() => (flag = !flag)}>swap</button>
<Current />
