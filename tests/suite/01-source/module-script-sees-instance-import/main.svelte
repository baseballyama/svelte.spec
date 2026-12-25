<script module>
	export function read() {
		return value;
	}
</script>

<script>
	import { value } from './value.js';
</script>

<p>{read()}</p>
