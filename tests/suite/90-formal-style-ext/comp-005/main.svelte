<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#key on}{#each [1,2] as _}{#each [1,2] as _}t<b>t</b>{:else}<b class="a">t</b>{/each}<b class="b">t</b>{/each}<div>t</div>{/key}<Child><div><section class="a"><span class="a">t</span>tt</section></div><b class="b">t</b></Child><i class="probe"></i>

<style>
	b + b + b {
		border-top-style: dotted;
	}
	div + .a ~ .b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
