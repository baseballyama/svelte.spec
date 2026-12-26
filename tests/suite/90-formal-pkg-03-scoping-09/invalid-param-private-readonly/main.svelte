<script lang="ts">
	class B {}
	class C extends B {
		constructor(private readonly x: number) {
			super();
		}
	}
</script>
