<script>
	import { run, x } from './run.js';

	run(99, () => x[1]());
	run(99, () => x[3]());
	run(99, () => x[5]());
	run(99, () => x[7]());
</script>
