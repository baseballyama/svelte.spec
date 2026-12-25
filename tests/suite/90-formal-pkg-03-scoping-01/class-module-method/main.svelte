<script module>
	const C = { kind: 'outer' };
	const K = class C { static kind = 'inner'; static read() { return C.kind; } };
	const r = () => [K.read(), C.kind];
</script>

<i>{r()[0]}</i><i>{r()[1]}</i>
