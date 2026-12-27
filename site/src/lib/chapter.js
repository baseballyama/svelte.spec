// Loads the compiled clause components of a chapter (universal, runs on server and client).

/** every spec document; lazy so a page only loads the chapter it shows */
const modules = import.meta.glob('../../../spec/*/*.md');

/**
 * @param {{ clauses: { key: string }[] }} chapter  a chapter from the table of contents
 * @returns {Promise<import('svelte').Component[]>}
 */
export async function load_clauses(chapter) {
	return Promise.all(
		chapter.clauses.map(async (c) => {
			const load = modules[`../../..${c.key}`];
			if (!load) throw new Error(`spec document ${c.key} not found`);
			const mod = /** @type {{ default: import('svelte').Component }} */ (await load());
			return mod.default;
		})
	);
}
