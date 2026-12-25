<script module>
	import a from './x.js';
	export function f() {
		a ??= 2;
	}
</script>
