<svelte:options customElement={{ tag: 'ce-t-config-scope-extend-state', extend: mixin }} />

<script module>
	let mixin = $state.raw(
		(C) =>
			class extends C {
				greet() {
					return 'hi';
				}
			}
	);

	export function reset() {
		mixin = null;
	}
</script>

<p>child</p>
