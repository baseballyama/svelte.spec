<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<span>t</span>t<Child><div class="a"><span class="a">t</span><div class="c"><p class="a">t</p><i>t</i>t</div><i>t</i></div><p>t</p><b slot="x">t</b>{#if on}<span>t</span><p class="c">t</p>{/if}</Child>{#if on}{#each [1,2] as _}<i class="a">t</i>{/each}{/if}<i class="probe"></i>

<style>
	span + b + .a {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
