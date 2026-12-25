<script lang="ts">
	class C {
		x = ($state({ n: 1 }) as any);
	}
	new C();
</script>
