<script lang="ts">
	const log = (...args: any[]) => {};

	abstract class Model {
		@log abstract save(): void;
	}
</script>
