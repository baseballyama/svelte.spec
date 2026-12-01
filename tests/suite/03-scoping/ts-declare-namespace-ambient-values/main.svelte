<script lang="ts">
	declare namespace N {
		const a: number;
		function f(): void;
	}
	declare module 'x' {
		export const y: number;
	}
	let b = 1;
</script>

<p>{b}</p>
