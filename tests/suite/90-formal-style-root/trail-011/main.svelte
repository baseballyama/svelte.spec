<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>{#each [1,2] as _}<p>t</p>{/each}<b slot="x">t</b></Child>t<section class="a">t</section><p>t</p><i class="probe"></i>

<style>
	p ~ :root {
		border-top-style: dotted;
	}
	.c > i > :root {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
