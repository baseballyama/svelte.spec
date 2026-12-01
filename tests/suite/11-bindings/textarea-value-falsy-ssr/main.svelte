<script>
	let zero = $state(0);
	let no = $state(false);
	let nul = $state(null);
	let undef = $state();
</script>

<textarea bind:value={zero}>child</textarea>
<textarea bind:value={no}>child</textarea>
<textarea bind:value={nul}>child</textarea>
<textarea bind:value={undef}>child</textarea>
