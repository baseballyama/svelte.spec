<script>
	let text = $state('a <b> & c');
</script>

<textarea bind:value={text}>ignored</textarea>
<output>{text}</output>
