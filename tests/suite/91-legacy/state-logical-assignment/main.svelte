<script>
	let a = 0;
	let b = 1;
	let c = null;
	let d = 'kept';
	function go() {
		a ||= 'a';
		b &&= 'b';
		c ??= 'c';
		d ??= 'replaced';
	}
</script>

<button on:click={go}>go</button>
<p>{a} {b} {c} {d}</p>
