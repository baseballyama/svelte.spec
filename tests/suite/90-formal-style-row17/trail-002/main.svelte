<script>
	let on = $state(true);
	let off = $state(false);
</script>

<section class="a"><i class="a">t</i></section>{#if on}{#each [1,2] as _}{#if off}t<p>t</p>{/if}<span>t</span>{/each}{/if}<i class="probe"></i>

<style>
	.a ~ :root {
		border-top-style: dotted;
	}
	.c + :root {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
