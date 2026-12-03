<script>
	import Sub from './Sub.svelte';
	let a = $state();
	let b = $state();
</script>

<Sub bind:this={a} />
<Sub bind:this={b} />
<button onclick={() => a.increment()}>a</button>
