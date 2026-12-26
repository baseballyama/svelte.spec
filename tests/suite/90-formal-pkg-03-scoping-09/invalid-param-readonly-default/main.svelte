<script lang="ts">
	class B {}
	class C extends B {
		constructor(readonly x: number = 1) {
			super();
		}
	}
</script>
