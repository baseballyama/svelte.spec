<svelte:options
	customElement={{
		tag: 'ce-t-config-scope-module',
		shadow: 'none',
		extend: (C) => mixin(C)
	}}
/>

<script module>
	function mixin(C) {
		return class extends C {
			greet() {
				return 'hi from module';
			}
		};
	}
</script>

<p>child</p>
