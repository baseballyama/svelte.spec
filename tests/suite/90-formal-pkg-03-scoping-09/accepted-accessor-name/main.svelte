<script lang="ts">
	class C {
		accessor = 1;
		static accessor() {}
	}
	class D {
		get accessor() {
			return 1;
		}
	}
</script>
