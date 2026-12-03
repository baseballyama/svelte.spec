<svelte:options runes />
<script>
	// a literal without the code points before the tested one (see the note on the reference's shared regular expression state in sec-text-warnings)
	let z = 'zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz';
	let b = `y\u{2066}z`;
</script>

<p>{z}{b}</p>
