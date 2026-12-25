<script>
	import { run, x } from './run.js';

	run(99, () => x[3]());
	run(99, () => x[7]());
	run(99, () => x[6](2));
</script>
