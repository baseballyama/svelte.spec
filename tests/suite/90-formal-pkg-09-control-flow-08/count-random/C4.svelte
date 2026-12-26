<script>
	let { xs } = $props();
</script>

{#each xs as x (x.t)}{x.t} {/each}<p>end</p>
