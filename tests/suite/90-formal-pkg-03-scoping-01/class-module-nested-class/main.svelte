<script module>
	const C = { kind: 'outer' };
	const K = class C { static kind = 'inner'; static read() { return class C { static kind = 'nested'; static read() { return C.kind; } }.read(); } };
	const r = () => [K.read(), C.kind];
</script>

<i>{r()[0]}</i><i>{r()[1]}</i>
