<script module>
	const C = { kind: 'outer' };
	const K = class C { static kind = 'inner'; static value = (() => ((f) => f())(() => C.kind))(); };
	const r = () => [K.value, C.kind];
</script>

<i>{r()[0]}</i><i>{r()[1]}</i>
