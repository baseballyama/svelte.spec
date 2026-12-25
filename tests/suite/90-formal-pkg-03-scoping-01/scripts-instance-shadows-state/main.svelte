<script module>
	const b = 'module';
	const read = () => b;
</script>

<script>
	let b = $state('instance');
	const set = () => (b = '');
	const r = () => b;
</script>

<i>{read()}</i><i>{r()}</i><i>{b}</i>
