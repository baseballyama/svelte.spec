<script module>
	function read() {
		const r = [b];
		{
			const b = 'block';
			r.push(b);
		}
		return r.join();
	}
</script>

<script>
	import { b } from './dep.js';
</script>

<i>{read()}</i>
