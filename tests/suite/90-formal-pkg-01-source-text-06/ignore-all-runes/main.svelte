<p>x</p>
<!-- svelte-ignore state_referenced_locally, perf_avoid_inline_class, perf_avoid_nested_class, non_reactive_update, legacy_component_creation, bidirectional_control_characters -->
<script>
	import C from './C.svelte';
	let a = $state(0);
	let b = a;
	let n = 1;
	export function f() {
		n = 2;
		class A {}
		return [A, new (class {})()];
	}
	if (b > 1) {
		new C({ target: null });
	}
	const s = "\u202a";
</script>

{b}{n}{s}
