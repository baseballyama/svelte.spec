<script module>
	const K = class C { static read() { return typeof C; } };
	const r = () => [K.read(), typeof C];
</script>

<i>{r()[0]}</i><i>{r()[1]}</i>
