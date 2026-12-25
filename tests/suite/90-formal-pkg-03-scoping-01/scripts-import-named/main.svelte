<script module>
	const read = () => b;
</script>

<script>
	import { b } from './dep.js';
	const r = () => b;
</script>

<i>{read()}</i><i>{r()}</i><i>{b}</i>
