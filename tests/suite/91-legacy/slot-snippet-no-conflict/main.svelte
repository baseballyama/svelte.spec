<script>
	export let s;
</script>

{#snippet local()}<slot />{/snippet}
<p>{typeof s}</p>
