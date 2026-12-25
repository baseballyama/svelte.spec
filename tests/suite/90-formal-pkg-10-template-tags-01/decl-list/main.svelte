<script>
	let a = 'A';
	let b = 'B';
	let o = { p: 'P', q: ['Q', 'R'] };
	let yes = true;
</script>

{const { p } = o, [q] = o.q, r = p + q}<p>{r}</p>
