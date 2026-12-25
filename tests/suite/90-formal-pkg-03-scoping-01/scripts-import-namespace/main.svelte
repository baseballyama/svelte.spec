<script module>
	const read = () => x.b;
</script>

<script>
	import * as x from './dep.js';
	const r = () => x.b;
</script>

<i>{read()}</i><i>{r()}</i><i>{x.b}</i>
