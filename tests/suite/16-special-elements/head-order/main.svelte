<script>
	import A from './A.svelte';
	import B from './B.svelte';
	let extra = $state(false);
</script>

<A {extra} />
<B />
<button onclick={() => (extra = true)}>extra</button>
