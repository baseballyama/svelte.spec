<script lang="ts">
	class B {}
	class C extends B {
		constructor(a: number, private b: string) {
			super();
		}
	}
</script>
