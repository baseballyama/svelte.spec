<script>
	import Counter from './Counter.svelte';
	let on = true;
</script>

{#if on}<p><slot><Counter label="f" /></slot></p>{/if}<button onclick={() => { on = !on }}>on</button>
