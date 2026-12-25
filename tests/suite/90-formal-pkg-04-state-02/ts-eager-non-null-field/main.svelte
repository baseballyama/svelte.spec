<script lang="ts">
	class C {
		x = $state.eager({ n: 1 })!;
	}
	new C();
</script>
