<script module>
	const C = { kind: 'outer' };
	const K = class C { static kind = 'inner'; static read(C) { return C.kind; } };
	const r = () => [K.read({ kind: 'parameter' }), C.kind];
</script>

<i>{r()[0]}</i><i>{r()[1]}</i>
