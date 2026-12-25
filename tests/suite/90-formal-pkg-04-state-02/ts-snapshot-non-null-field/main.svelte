<script lang="ts">
	class C {
		x = $state.snapshot({ n: 1 })!;
	}
	new C();
</script>
