<script module>
	const read = () => x;
</script>

<script>
	import x from './dep.js';
	const r = () => x;
</script>

<i>{read()}</i><i>{r()}</i><i>{x}</i>
