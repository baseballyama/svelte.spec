<script module>
	import { define } from './define.js';
	define();
</script>

<script>
	let { value = { a: 1 } } = $props();
</script>

<svg><foreignObject><setter-in-foreign data={value}></setter-in-foreign></foreignObject></svg>
