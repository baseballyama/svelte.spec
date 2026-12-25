<script>
	export let fade;
	const p = Promise.resolve(() => ({ duration: 100 }));
</script>

{#await p then fade}<p transition:fade>x</p>{/await}
