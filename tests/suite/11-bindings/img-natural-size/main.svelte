<script>
	let w = $state('none');
	let h = $state('none');
</script>

<img alt="" bind:naturalWidth={w} bind:naturalHeight={h} />
<output>{w} {h}</output>
