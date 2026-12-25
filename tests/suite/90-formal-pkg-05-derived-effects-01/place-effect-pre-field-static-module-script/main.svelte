<script module>
	class C {
		static x = $effect.pre(() => {});
	}
	new C();
</script>
