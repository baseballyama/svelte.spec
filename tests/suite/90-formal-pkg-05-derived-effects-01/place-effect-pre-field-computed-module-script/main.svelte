<script module>
	class C {
		['x'] = $effect.pre(() => {});
	}
	new C();
</script>
