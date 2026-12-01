<script>
	let v = $state();
	let w = $state('bound');
</script>

<textarea bind:value={v}>child</textarea>
<textarea bind:value={w}>child</textarea>
<output>{String(v)} {w}</output>
