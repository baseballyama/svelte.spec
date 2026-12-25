<script lang="ts">
	class C {
		x = ($state.snapshot({ n: 1 }) as any);
	}
	new C();
</script>
