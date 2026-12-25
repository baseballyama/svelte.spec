<script>
	import Stepper from './Stepper.svelte';
</script>

<Stepper onincrement={(n) => console.log('increment ' + n)} onclick={() => console.log('click')} />
