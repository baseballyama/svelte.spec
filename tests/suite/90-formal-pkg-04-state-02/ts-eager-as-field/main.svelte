<script lang="ts">
	class C {
		x = ($state.eager({ n: 1 }) as any);
	}
	new C();
</script>
