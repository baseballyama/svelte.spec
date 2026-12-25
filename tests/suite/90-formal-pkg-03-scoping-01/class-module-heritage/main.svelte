<script module>
	const C = { kind: 'outer' };
	const K = class C extends Object.assign(class {}, { read: () => C.kind }) { static kind = 'inner'; };
	const r = () => [K.read(), C.kind];
</script>

<i>{r()[0]}</i><i>{r()[1]}</i>
