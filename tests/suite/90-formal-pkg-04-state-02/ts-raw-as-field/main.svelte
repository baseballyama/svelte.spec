<script lang="ts">
	class C {
		x = ($state.raw({ n: 1 }) as any);
	}
	new C();
</script>
