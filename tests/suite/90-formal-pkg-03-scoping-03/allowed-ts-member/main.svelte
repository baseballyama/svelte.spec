<script lang="ts">
	const c = { x: 1 };
	(c as any).x = 2;
	c!.x++;
	(c.x as any) = 3;
</script>
