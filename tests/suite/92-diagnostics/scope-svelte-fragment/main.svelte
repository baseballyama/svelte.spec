<script>
	import Widget from "./Widget.svelte";
</script>

<Widget>
	<svelte:fragment slot="a" accesskey="x" role="bogus" scope="col">
		<img src="x.png" />
	</svelte:fragment>
</Widget>
