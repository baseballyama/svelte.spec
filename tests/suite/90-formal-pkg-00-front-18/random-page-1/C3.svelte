<script>
	import { run, x } from './run.js';

	run(99, () => x[5]());
	run(99, () => x[6](2));
	run(99, () => x[1]());
</script>
