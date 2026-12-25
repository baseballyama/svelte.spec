<script>
	let v = $state('bound');
	let x = $state('c');
</script>

<textarea bind:value={v}>child {x}</textarea>
<output>{v}</output>
