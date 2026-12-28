/**
 * `execFileSync` for calls of svelte-model with a `timeout`.
 *
 * What a generator writes must not depend on the speed of the machine. A call can exceed its time because
 * other processes use the machine, and rarely (see tools/check-lean-tests.js) because it never gets its
 * input. So a call that was stopped for its time is repeated, with a longer time, before the error is
 * thrown. In a search with FUZZ the error is thrown at once, and the generators skip the component.
 */
import { execFileSync as exec } from 'node:child_process';

/** @type {(file: string, args: string[], options: any) => any} */
export const execFileSync = (file, args, options) => {
	for (let attempt = 1; ; attempt++) {
		try {
			return exec(file, args, options?.timeout ? { ...options, timeout: options.timeout * attempt * attempt } : options);
		} catch (e) {
			if (/** @type {any} */ (e).code !== 'ETIMEDOUT' || attempt === 4 || process.env.FUZZ) throw e;
		}
	}
};
